module

public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.field_test
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.chart_arc

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Let `I` be a closed substack of `Z` containing the image of some point of the centre `W`, and let
`L` be a closed substack of the deformation space of `W ⟶ Z` which is the pullback of `I` away from
the zero fibre. Then `L` meets the zero fibre. -/
theorem StackDeformationSpace.meets_zero_of_centre_point {K : Type u} [Field K]
    {W Z : StackOver (Spec (CommRingCat.of K))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (hZ : IsSeparatedDMFiniteType Z)
    (I : ClosedSubstack Z.X) (L : ClosedSubstack D.total.X)
    (ho : L.inverseImage (D.zero.openComplement D.total).2.left =
      I.inverseImage D.openProjection.left)
    (b : StackFieldPoint (I.inverseImage w.left).toStack.toSchPseudofunctor) :
    (Set.range (ClosedSubstack.pointsMap L) ∩
      Set.range (ClosedSubstack.pointsMap D.zero)).Nonempty := by
  obtain ⟨T, p, haff, -, het, hsur⟩ := exists_affine_etale_atlas Z hZ.1 hZ.2.2
  obtain ⟨U, i, j, hi, hcart⟩ := exists_scheme_closed_chart w.left D.centreClosed p.left
  obtain ⟨a, ha, hp⟩ := D.chart T p het U i j hcart
  have hje := isRepresentableWith_fst_of_isTwoCartesian hcart het
  have hjs := isRepresentableWith_fst_of_isTwoCartesian hcart hsur
  obtain ⟨F, hF, y, hy, -⟩ := exists_field_chart_test j hje hjs (I.inverseImage w.left) b
  obtain ⟨z, hz, -⟩ := D.lift_chart_arc I L ho i T.hom p.left j hcart a ha hp y
    ((ClosedSubstack.mem_inverseImage_iff I w.left _ _).mp hy)
  have hs : IsSpecOfField (Spec (CommRingCat.of F)) := IsSpecOfField.ofSpec (CommRingCat.of F) (Field.toIsField _)
  have hl := (ClosedSubstack.mem_inverseImage_iff L (D.zero.inclusionOver D.total).left _ z).mp hz
  exact ⟨_, ⟨Quot.mk _ ⟨_, hs, ⟨z.obj, hl⟩⟩, rfl⟩, ⟨Quot.mk _ ⟨_, hs, z⟩, rfl⟩⟩

end HodgeAtoms.Stack
