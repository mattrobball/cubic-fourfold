module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion of stacks, fibrewise fully faithful, reflects
specialization of stack points: if the image of `x'` specializes the
image of `x` in the target, then `x'` specializes `x` in the source.
Step of `cartesian_chart_lift_package`. -/
@[blueprint "cartesian_chart_lift_reflect_specializes"]
theorem cartesianChartLift_reflect_specializes {X Y : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom X Y) (hi : IsClosedImmersion i)
    (hff : ∀ U : Scheme.{u}, ((i.app ⟨op U⟩).toFunctor).FullyFaithful)
    {x' x : dmFiniteTypeProperStacks.points X}
    (h : @Specializes _ (dmFiniteTypeProperStacks.pointsTopology Y)
      (stackPointsMap i x') (stackPointsMap i x)) :
    @Specializes _ (dmFiniteTypeProperStacks.pointsTopology X) x' x := by
  have hcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) (stackPointsMap i) := by
    rw [continuous_def]
    intro s hs
    have hs' : ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) Y),
        IsOpen ((StackPoints.ofScheme p) ⁻¹' s) :=
      StackPoints.isOpen_iff_ofScheme.mp hs
    have hcomp : ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X),
        (StackPoints.ofScheme p) ⁻¹' (stackPointsMap i ⁻¹' s) =
          (StackPoints.ofScheme (p.vcomp i)) ⁻¹' s := by
      intro U p
      ext u
      show stackPointsMap i (StackPoints.ofScheme p u) ∈ s ↔
        StackPoints.ofScheme (p.vcomp i) u ∈ s
      rw [stackPointsMap_ofScheme_comp]
      exact Iff.rfl
    have hgoal : @IsOpen (StackPoints X) (StackPoints.instTopologicalSpace X)
        (stackPointsMap i ⁻¹' s) :=
      StackPoints.isOpen_iff_ofScheme.mpr (fun U p => by
        rw [hcomp]; exact hs' U (p.vcomp i))
    exact hgoal
  have hinj : Function.Injective (stackPointsMap i) :=
    stackPointsMap_injective_of_fullyFaithful i hff
  have hclosed : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) (stackPointsMap i) := by
    apply IsClosedImmersion.isClosedMap_points i hi (stackPointsMap i)
    intro T t s
    rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
    exact stackPointsMap_ofScheme_comp t i s
  rw [@specializes_iff_forall_open _ (dmFiniteTypeProperStacks.pointsTopology Y)] at h
  rw [@specializes_iff_forall_open _ (dmFiniteTypeProperStacks.pointsTopology X)]
  intro s hs hx
  by_contra hx'
  have hxW : stackPointsMap i x ∈ (stackPointsMap i '' sᶜ)ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    intro y hy hfy
    obtain rfl := hinj hfy
    exact hy hx
  have hmem := h _ (hclosed sᶜ (@IsOpen.isClosed_compl _ (dmFiniteTypeProperStacks.pointsTopology X) _ hs)).isOpen_compl hxW
  exact hmem ⟨x', hx', rfl⟩

end HodgeAtoms.Stack
