module

public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An integral test family in the deformation lying over the prescribed subscheme
and meeting the punctured family lies entirely in the closure. -/
theorem StackDeformationSpace.mem_of_integral_family {B : Scheme.{u}}
    {W Z : StackOver B} {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (I : ClosedSubstack Z.X) (L : ClosedSubstack D.total.X)
    (ho : L.inverseImage (D.zero.openComplement D.total).2.left =
      I.inverseImage D.openProjection.left)
    {U : Scheme.{u}} [IsIntegral U] (x : D.total.X.toSchPseudofunctor.obj ⟨op U⟩)
    (hp : I.objects.prop ⟨op U⟩ ((D.projection.left.app ⟨op U⟩).toFunctor.obj x))
    (hn : ¬ D.zero.objects.prop ⟨op U⟩ x) : L.objects.prop ⟨op U⟩ x := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points D.total.X) :=
    dmFiniteTypeProperStacks.pointsTopology D.total.X
  let C (A : ClosedSubstack D.total.X) := StackPoints.ofObj x ⁻¹' Set.range A.pointsMap
  have hc (A : ClosedSubstack D.total.X) : IsClosed (C A) :=
    A.pointsMap_isClosed_range.preimage (ofObj_continuous x)
  have hne : Set.Nonempty (C D.zero)ᶜ := by
    by_contra h
    exact hn (D.zero.mem_of_isReduced_of_points x fun t => by
      by_contra ht
      exact h ⟨t, ht⟩)
  have hd : Dense (C D.zero)ᶜ := (hc D.zero).isOpen_compl.dense hne
  have hsub : (C D.zero)ᶜ ⊆ C L := by
    intro t ht
    let a : StackFieldPoint D.total.X.toSchPseudofunctor :=
      ⟨Spec (U.residueField t), ⟨U.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (D.total.X.toSchPseudofunctor.map (U.fromSpecResidueField t).op.toLoc).toFunctor.obj x⟩
    have hm (A : ClosedSubstack D.total.X) (h : A.objects.prop ⟨op a.S⟩ a.x) : t ∈ C A := by
      change StackPoints.ofObj x t ∈ Set.range A.pointsMap
      rw [StackPoints.ofObj_eq_quot_mk]
      exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, h⟩⟩, rfl⟩
    obtain ⟨y, hy⟩ := ClosedSubstack.openComplement_fieldPoint D.total D.zero a
      (fun hz => ht (hm D.zero hz))
    let j := (D.zero.openComplement D.total).2.left
    change (j.app ⟨op a.S⟩).toFunctor.obj y = a.x at hy
    have hp' : (I.inverseImage D.projection.left).objects.prop ⟨op U⟩ x :=
      (ClosedSubstack.mem_inverseImage_iff I _ _ x).mpr hp
    have := (I.inverseImage D.projection.left).isClosedUnderMapObj
    have ha : (I.inverseImage D.projection.left).objects.prop ⟨op a.S⟩ a.x :=
      (I.inverseImage D.projection.left).objects.map_obj hp' (U.fromSpecResidueField t).op.toLoc
    apply hm L
    rw [← hy]
    apply (ClosedSubstack.mem_inverseImage_iff L j _ y).mp
    change (L.inverseImage (D.zero.openComplement D.total).2.left).objects.prop _ y
    rw [ho, D.openProjection_left]
    apply (ClosedSubstack.mem_inverseImage_iff I _ _ y).mpr
    have hb := (ClosedSubstack.mem_inverseImage_iff I D.projection.left _ a.x).mp ha
    rw [← hy] at hb
    exact hb
  exact L.mem_of_isReduced_of_points x fun t => closure_minimal hsub (hc L) (hd t)

end HodgeAtoms.Stack
