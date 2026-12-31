module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.RingTheory.Smooth.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_exists_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_pair_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_equalization

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- The chart-lift category for `p` is filtered, assuming `X` is Deligne–Mumford.
Its objects are total-site objects `U`
with an element of `p` over `U`, étale charts `V` of `X`, and lifts `U → V` over `X`;
its morphisms are `chartLiftHom`s, which require point compatibility, the square
equality of underlying algebraic-space maps, and `hComparison`: compatibility over
`X` with the 2-isomorphisms defining the lifts. The last condition excludes
morphisms that agree on underlying maps but differ by a nontrivial 2-automorphism
over `X` (e.g. for charts of `BG`), which could not be equalized by refinement.
The Deligne–Mumford hypothesis is essential for nonemptiness: étale charts of
`X` through the point need not exist otherwise (e.g. `X = B G_m` has none). -/
@[blueprint "relative_cotangent_stalk_chart_lift_filtered"]
theorem chartLiftIsFiltered (hX : IsDeligneMumford X) (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    IsFiltered (ChartLift hS f hf a p) := by
  exact
    { cocone_objs := by
        intro k₁ k₂
        obtain ⟨k₃, ⟨i₁⟩, ⟨i₂⟩⟩ := chartLiftPairCommonRefinement hS f hf a p k₁ k₂
        exact ⟨k₃, i₁, i₂, trivial⟩
      cocone_maps := by
        intro k c s t
        exact chartLiftEqualization hS f hf a p s t
      nonempty := by
        obtain ⟨d⟩ := IsFiltered.nonempty (C := (p.fiber.Elements)ᵒᵖ)
        obtain ⟨k, _⟩ := chartLiftExistsHom hS f hf a hX p d
        exact ⟨k⟩ }

end HodgeAtoms.Stack
