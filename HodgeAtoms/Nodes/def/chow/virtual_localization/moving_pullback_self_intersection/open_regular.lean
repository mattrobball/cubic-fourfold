module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_contain
public import Mathlib.AlgebraicGeometry.Properties

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A parameter cutting out a closed locus is regular on every reduced chart mapping
openly into an integral substack meeting the complement of that locus. -/
theorem IntegralClosedSubstack.regular_of_open_chart {B : Scheme.{u}} {X : StackOver B}
    (L : IntegralClosedSubstack X) (Z : ClosedSubstack X.X) (hn : ¬ L.W ≤ Z)
    {P : Scheme.{u}} [IsReduced P] (p : P → dmFiniteTypeProperStacks.points L.W.toStack)
    (hp : @IsOpenMap P (dmFiniteTypeProperStacks.points L.W.toStack) _
      (dmFiniteTypeProperStacks.pointsTopology L.W.toStack) p)
    (t : Γ(P, ⊤)) (ht : ∀ x : P, x ∉ P.basicOpen t →
      L.W.pointsMap (p x) ∈ Set.range Z.pointsMap) : t ∈ nonZeroDivisors Γ(P, ⊤) := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points L.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology L.W.toStack
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points L.W.toStack) := L.irreducible
  let U := (L.W.pointsMap ⁻¹' Set.range Z.pointsMap)ᶜ
  have hu : IsOpen U :=
    (Z.pointsMap_isClosed_range.preimage L.W.pointsMap_embedding.continuous).isOpen_compl
  have hne : U.Nonempty := by
    by_contra he
    apply hn
    apply cartier_closedSubstack_le_of_range_points_subset L Z
    rintro _ ⟨x, rfl⟩
    by_contra hx
    exact he ⟨x, hx⟩
  have hd : Dense (p ⁻¹' U) := (hu.dense hne).preimage hp
  have h (s : Γ(P, ⊤)) (hs : s * t = 0) : s = 0 := by
    by_contra hne'
    have hbo : P.basicOpen s ≠ ⊥ := mt (basicOpen_eq_bot_iff s).mp hne'
    obtain ⟨x, hx, hu'⟩ := hd.inter_open_nonempty _ (P.basicOpen s).isOpen
      ((P.basicOpen s).ne_bot_iff_nonempty.mp hbo)
    have hx' : x ∈ P.basicOpen t := by
      by_contra hxt
      exact hu' (ht x hxt)
    have hxt : x ∈ P.basicOpen s ⊓ P.basicOpen t := ⟨hx, hx'⟩
    rw [← Scheme.basicOpen_mul, (basicOpen_eq_bot_iff _).mpr hs] at hxt
    exact hxt
  exact mem_nonZeroDivisors_iff.mpr ⟨fun s hs => h s ((mul_comm s t).trans hs), h⟩

end HodgeAtoms.Stack
