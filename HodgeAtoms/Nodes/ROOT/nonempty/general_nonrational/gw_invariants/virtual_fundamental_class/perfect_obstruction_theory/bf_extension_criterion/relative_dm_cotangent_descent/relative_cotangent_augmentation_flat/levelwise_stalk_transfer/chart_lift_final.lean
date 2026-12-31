module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
import Mathlib.CategoryTheory.Sites.Point.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.CategoryTheory.Limits.Final
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_exists_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_common_refinement
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)

include hX in
/-- The forgetful functor from affine chart-lifts to the elements of the point is final. -/
@[blueprint "relative_cotangent_stalk_chart_lift_final"]
theorem chartLiftFunctorFinal (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    Functor.Final (chartLiftFunctor hS f hf a p) := by
  -- Finality needs only connected comma categories. Each pair `(Y₁, a₁)`, `(Y₂, a₂)`
  -- over `d` maps to the common successor `(Y, w)` supplied by
  -- `chartLiftCommonRefinement`, giving a zigzag of length two; nonemptiness is
  -- `chartLiftExistsHom`. (The common-predecessor form used by
  -- `Functor.final_of_exists_hom_of_exists_refinement` is not asserted.)
  refine ⟨fun d => ?_⟩
  obtain ⟨Y₀, ⟨f₀⟩⟩ := chartLiftExistsHom hS f hf a hX p d
  have : Nonempty (StructuredArrow d (chartLiftFunctor hS f hf a p)) :=
    ⟨StructuredArrow.mk f₀⟩
  refine zigzag_isConnected fun j₁ j₂ => ?_
  obtain ⟨Y, q₁, q₂, w, hw₁, hw₂⟩ :=
    chartLiftCommonRefinement hS f hf a hX p d j₁.right j₂.right j₁.hom j₂.hom
  exact Zigzag.of_hom_inv
    (StructuredArrow.homMk q₁ hw₁ : j₁ ⟶ StructuredArrow.mk w)
    (StructuredArrow.homMk q₂ hw₂ : j₂ ⟶ StructuredArrow.mk w)

end HodgeAtoms.Stack
