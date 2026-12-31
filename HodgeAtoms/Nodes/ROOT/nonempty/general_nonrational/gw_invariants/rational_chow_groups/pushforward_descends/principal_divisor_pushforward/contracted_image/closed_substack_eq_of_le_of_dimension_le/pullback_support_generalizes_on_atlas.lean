module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- On an étale atlas of a larger integral closed substack, every point over a strictly smaller
integral closed substack is a specialization of a point outside that support. -/
@[blueprint "integralClosedSubstack_pullback_support_generalizes_on_atlas"]
theorem integralClosedSubstack_pullback_support_generalizes_on_atlas {B : Scheme.{u}}
    {Y : StackOver B} {A C : IntegralClosedSubstack Y} (hlt : A.W < C.W)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) C.W.toStack)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∀ z : {u : U // u ∈
      (StackPoints.ofScheme (p.vcomp (C.W.inclusionOver Y).left)) ⁻¹' Set.range A.W.pointsMap},
      ∃ y : U,
        y ∉ (StackPoints.ofScheme (p.vcomp (C.W.inclusionOver Y).left)) ⁻¹'
          Set.range A.W.pointsMap ∧ z.1 ∈ closure ({y} : Set U) := by
  intro z
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points C.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology C.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  obtain ⟨η, hη⟩ := integral_points_generic C
  have hηA : (C.W.pointsMap η : StackPoints Y.X) ∉
      (Set.range A.W.pointsMap : Set (StackPoints Y.X)) := by
    intro hηA
    have hpre : IsClosed (C.W.pointsMap ⁻¹'
        (Set.range A.W.pointsMap : Set (StackPoints Y.X))) :=
      A.W.pointsMap_isClosed_range.preimage C.W.pointsMap_embedding.continuous
    have hsingle : ({η} : Set (dmFiniteTypeProperStacks.points C.W.toStack)) ⊆
        C.W.pointsMap ⁻¹' (Set.range A.W.pointsMap : Set (StackPoints Y.X)) := by
      rintro x rfl
      exact hηA
    have hwhole : (Set.univ : Set (dmFiniteTypeProperStacks.points C.W.toStack)) ⊆
        C.W.pointsMap ⁻¹' (Set.range A.W.pointsMap : Set (StackPoints Y.X)) := by
      calc
        Set.univ = closure ({η} : Set (dmFiniteTypeProperStacks.points C.W.toStack)) := hη.def.symm
        _ ⊆ C.W.pointsMap ⁻¹' (Set.range A.W.pointsMap : Set (StackPoints Y.X)) :=
          closure_minimal hsingle hpre
    have hC_range : (Set.range C.W.pointsMap : Set (StackPoints Y.X)) ⊆
        (Set.range A.W.pointsMap : Set (StackPoints Y.X)) := by
      rintro _ ⟨x, rfl⟩
      exact hwhole (Set.mem_univ x)
    have hle : C.W ≤ A.W := by
      apply ClosedSubstack.le_iff.mpr
      intro T x hx
      let i := (ClosedSubstack.inclusionOver Y C.W).left
      refine IntegralClosedSubstack.map_mem_of_fieldPoints C i A.W ?_ T ⟨x, hx⟩
      intro a
      let a₀ : StackFieldPoint Y.X.toSchPseudofunctor :=
        ⟨a.S, a.isSpecOfField, (i.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      have ha : C.W.pointsMap (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
          (Set.range A.W.pointsMap : Set (StackPoints Y.X)) := hC_range (Set.mem_range_self _)
      obtain ⟨b, hb⟩ := ha
      change A.W.pointsMap b =
        (Quot.mk _ ⟨a₀.S, a₀.isSpecOfField, a₀.x⟩ : StackPoints Y.X) at hb
      revert hb
      induction b using Quot.ind with
      | mk b =>
        intro hb
        let b₀ : StackFieldPoint Y.X.toSchPseudofunctor :=
          ⟨b.S, b.isSpecOfField, b.x.obj⟩
        exact A.W.mem_of_points_eq a₀ b₀ hb.symm b.x.property
    exact (not_le_of_gt hlt) hle
  have hηz : η ⤳ StackPoints.ofScheme p z.1 := by
    exact hη.specializes (Set.mem_univ _)
  obtain ⟨y, hy, hyη⟩ :=
    etaleAtlas_lift_generization (C.W.toStackOver Y)
      (closedSubstack_inherits_stack_properties Y C) p hEt hSurj z.1 η hηz
  have hcomp : C.W.pointsMap (StackPoints.ofScheme p y) =
      StackPoints.ofScheme (p.vcomp (C.W.inclusionOver Y).left) y := by
    rfl
  refine ⟨y, ?_, ?_⟩
  · intro hyA
    change (StackPoints.ofScheme (p.vcomp (C.W.inclusionOver Y).left) y : StackPoints Y.X) ∈
      (Set.range A.W.pointsMap : Set (StackPoints Y.X)) at hyA
    apply hηA
    have hmem : C.W.pointsMap η ∈ Set.range A.W.pointsMap :=
      (congrArg C.W.pointsMap hyη) ▸ (hcomp.symm ▸ hyA)
    exact hmem
  · exact specializes_iff_mem_closure.mp hy

end HodgeAtoms.Stack
