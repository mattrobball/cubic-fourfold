module

public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.integral_family
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A special value of an integral family over the prescribed subscheme lifts the
corresponding point of the centre to the special fibre of the closure. -/
theorem StackDeformationSpace.fibre_lift_of_integral_family {B : Scheme.{u}}
    {W Z : StackOver B} {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (I : ClosedSubstack Z.X) (L : ClosedSubstack D.total.X)
    (ho : L.inverseImage (D.zero.openComplement D.total).2.left =
      I.inverseImage D.openProjection.left)
    {U : Scheme.{u}} [IsIntegral U] (x : D.total.X.toSchPseudofunctor.obj ⟨op U⟩)
    (hp : I.objects.prop ⟨op U⟩ ((D.projection.left.app ⟨op U⟩).toFunctor.obj x))
    (hn : ¬ D.zero.objects.prop ⟨op U⟩ x)
    {S : Scheme.{u}} (t : S ⟶ U) (y : W.X.toSchPseudofunctor.obj ⟨op S⟩)
    (hz : D.zero.objects.prop ⟨op S⟩
      ((D.total.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj x))
    (hy : Nonempty ((D.projection.left.app ⟨op S⟩).toFunctor.obj
      ((D.total.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj x) ≅
      (w.left.app ⟨op S⟩).toFunctor.obj y)) :
    ∃ z : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj ⟨op S⟩,
      (L.inverseImage (D.zero.inclusionOver D.total).left).objects.prop ⟨op S⟩ z ∧
      Nonempty ((D.zeroProjection.left.app ⟨op S⟩).toFunctor.obj z ≅ y) := by
  let R : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op S⟩
  let z : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj R :=
    ⟨(D.total.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj x, hz⟩
  refine ⟨z, (ClosedSubstack.mem_inverseImage_iff L _ R z).mpr ?_, ?_⟩
  · have := L.isClosedUnderMapObj
    exact L.objects.map_obj (D.mem_of_integral_family I L ho x hp hn) t.op.toLoc
  obtain ⟨c⟩ := D.zeroProjection_comm
  let e : (w.left.app R).toFunctor.obj ((D.zeroProjection.left.app R).toFunctor.obj z) ≅
      (D.projection.left.app R).toFunctor.obj z.obj :=
    ⟨(c.hom.as.app R).toNatTrans.app z, (c.inv.as.app R).toNatTrans.app z,
      congrArg (fun m => (m.as.app R).toNatTrans.app z) c.hom_inv_id,
      congrArg (fun m => (m.as.app R).toNatTrans.app z) c.inv_hom_id⟩
  have hff := isClosedImmersion_fibrewise_fullyFaithful w.left D.centreClosed S
  have : (w.left.app R).toFunctor.Faithful := hff.1
  have : (w.left.app R).toFunctor.Full := hff.2
  exact ⟨(w.left.app R).toFunctor.preimageIso (e ≪≫ hy.some)⟩

end HodgeAtoms.Stack
