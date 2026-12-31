module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.orders_back
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.generic_components
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_coefficient
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_vanish
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- The proper pushforward of a fundamental cycle vanishes outside the
point-set image of the closed substack. -/
theorem regularSpecialization_offSupport {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (F : ClosedSubstack X.X) (d : ℤ) (η : StackPoints Y.X)
    (hη : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X)) η = m ∧ (m : ℤ) = d)
    (ho : η ∉ stackPointsMap p.left '' Set.range F.pointsMap) :
    rationalCyclePointCoefficient η ((rationalCycleBasisComparison Y hY d).choose
      (cyclePushforward hX hY p hp d
        (closedSubstackFundamentalCycle_existsUnique X hX F d).exists.choose)) = 0 := by
  obtain ⟨W, T, t, hw, ht, hs, he⟩ := (pointHeight_iff_substackDimension Y hY d η).mp hη
  have hd : 0 ≤ d := by obtain ⟨m, _, rfl⟩ := hη; exact Int.natCast_nonneg _
  rw [ite_eq_left hd] at hw
  rw [cartier_pointCoeff_eq_apply hY d _ (rationalCycleBasisComparison Y hY d).choose_spec
    ⟨W, hw, hd⟩ η ⟨T, t, ht, hs, he⟩]
  obtain ⟨V, hV⟩ := exists_closedSubstack_of_isClosed Y hY _
    (isClosedMap_stackPointsMap_of_isProper hX hY p hp _ (ClosedSubstack.pointsMap_isClosed_range F))
  refine cartier_cyclePushforward_apply_eq_zero hX hY p hp d _ _ V ?_ ?_
  · intro h
    have hm : η ∈ Set.range W.W.pointsMap := by
      rw [← cartier_range_ofScheme_atlas Y W.W t ht hs, ← he]
      exact subset_closure rfl
    obtain ⟨v, rfl⟩ := range_pointsMap_subset_of_le' h hm
    apply ho
    induction v using Quot.ind with
    | mk a => exact (hV ⟨a.S, a.isSpecOfField, a.x.1⟩).mp a.x.2
  · intro D hD a
    have hDF : D.1.W ≤ F := by
      by_contra hn
      exact hD (((closedSubstackFundamentalCycle_existsUnique X hX F d).exists.choose_spec D).2
        fun h => hn h.1)
    refine (hV ⟨a.S, a.isSpecOfField, _⟩).mpr ?_
    refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.1⟩, range_pointsMap_subset_of_le' hDF
      ⟨Quot.mk _ a, rfl⟩, ?_⟩
    exact stackPointsMap_mk p.left a.S a.isSpecOfField a.x.1

end HodgeAtoms.Stack
