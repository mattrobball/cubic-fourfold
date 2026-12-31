module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.CategoryTheory.Filtered.Final
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_filtered
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_affine_refinement

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- The category of affine chart-lifts is filtered, assuming `X` is Deligne-Mumford. -/
@[blueprint "relative_cotangent_stalk_chart_lift_affine_filtered"]
theorem chartLiftAffineIsFiltered (hX : IsDeligneMumford X) (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    IsFiltered (ObjectProperty.FullSubcategory
      (fun k : ChartLift hS f hf a p => IsAffineChartLift hS f hf a k)) := by
  have : IsFiltered (ChartLift hS f hf a p) := chartLiftIsFiltered hS f hf a hX p
  refine ObjectProperty.isFiltered _ ?_
  rw [ObjectProperty.final_ι_iff_of_isFilteredOrEmpty]
  intro X
  obtain ⟨Y, hY, hXY⟩ := chartLiftAffineRefinement hS f hf a p X
  exact ⟨Y, hY, hXY⟩

end HodgeAtoms.Stack
