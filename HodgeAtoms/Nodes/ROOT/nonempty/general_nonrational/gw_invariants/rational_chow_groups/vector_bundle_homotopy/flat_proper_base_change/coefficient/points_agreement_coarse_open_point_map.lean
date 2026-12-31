module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The agreement homeomorphism between the points of an algebraic space presheaf
and the points of its stack also intertwines the coarse point map and the stack
point map, for every morphism into the algebraic-space stack.
Step of `genericChartCoarseOpenAtlasRestrict_exists`. -/
@[blueprint "points_agreement_coarse_open_point_map"]
theorem pointsAgreement_coarseOpenPointMap (M : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) :
    ∃ e : @Homeomorph (Points M.obj)
        (dmFiniteTypeProperStacks.points (ofAlgSpace M)) inferInstance
        (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M)),
      ∀ {F : StackInGroupoids.{u}} (π : StackInGroupoids.Hom F (ofAlgSpace M))
        (a : StackPoints F),
        e (coarseOpenPointMap π a) = stackPointsMap π a := by
  obtain ⟨e, he⟩ := points_space_agreement_homeomorph M
  refine ⟨e, ?_⟩
  intro F π a
  refine StackPoints.ind ?_ a
  rintro ⟨S, hS, x⟩
  let aM : FieldPoint M.obj :=
    ⟨S, hS, pt M.obj ((π.app ⟨op S⟩).toFunctor.obj x)⟩
  have h1 : e (coarseOpenPointMap π (StackPoints.mk ⟨S, hS, x⟩)) =
      e (Points.mk aM) := by congr 1
  rw [h1, he aM, StackPoints.mk_eq_quot_mk, stackPointsMap_mk]
  rfl

end HodgeAtoms.Stack
