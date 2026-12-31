module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_dense
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The entire scheme-theoretic special fibre of the closure projects into the original
substack of the centre. -/
theorem StackDeformationSpace.fibre_le_inverseImage_centre {B : Scheme.{u}}
    {W Z : StackOver B} {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (T : ClosedSubstack W.X) (I : ClosedSubstack Z.X) (L : IntegralClosedSubstack D.total)
    (hi : ∀ (S : Scheme.{u}) (y : Z.X.toSchPseudofunctor.obj ⟨op S⟩),
        I.objects.prop ⟨op S⟩ y ↔
          ∃ x : W.X.toSchPseudofunctor.obj ⟨op S⟩, T.objects.prop ⟨op S⟩ x ∧
            Nonempty ((w.left.app ⟨op S⟩).toFunctor.obj x ≅ y))
    (hn : ¬ L.W ≤ D.zero)
    (ho : L.W.inverseImage (D.zero.openComplement D.total).2.left =
      I.inverseImage D.openProjection.left) :
    L.W.inverseImage (D.zero.inclusionOver D.total).left ≤
      T.inverseImage D.zeroProjection.left := by
  have hl : L.W ≤ I.inverseImage D.projection.left := by
    apply IntegralClosedSubstack.le_of_openComplement L D.zero _ hn
    rw [ho, D.openProjection_left]
    refine ClosedSubstack.le_iff.mpr fun R x hx => ?_
    refine (ClosedSubstack.mem_inverseImage_iff _ _ R x).mpr ?_
    refine (ClosedSubstack.mem_inverseImage_iff I D.projection.left R _).mpr ?_
    exact (ClosedSubstack.mem_inverseImage_iff I _ R x).mp hx
  refine ClosedSubstack.le_iff.mpr fun R x hx => ?_
  have hx' := (ClosedSubstack.mem_inverseImage_iff L.W _ R x).mp hx
  have hy := (ClosedSubstack.mem_inverseImage_iff I D.projection.left R _).mp
    (ClosedSubstack.le_iff.mp hl R _ hx')
  obtain ⟨z, hz, ⟨ez⟩⟩ := (hi R.as.unop _).mp hy
  obtain ⟨c⟩ := D.zeroProjection_comm
  let e : (w.left.app R).toFunctor.obj ((D.zeroProjection.left.app R).toFunctor.obj x) ≅
      (D.projection.left.app R).toFunctor.obj
        (((D.zero.inclusionOver D.total).left.app R).toFunctor.obj x) :=
    ⟨(c.hom.as.app R).toNatTrans.app x, (c.inv.as.app R).toNatTrans.app x,
      congrArg (fun m => (m.as.app R).toNatTrans.app x) c.hom_inv_id,
      congrArg (fun m => (m.as.app R).toNatTrans.app x) c.inv_hom_id⟩
  have hff := isClosedImmersion_fibrewise_fullyFaithful w.left D.centreClosed R.as.unop
  have : (w.left.app R).toFunctor.Faithful := hff.1
  have : (w.left.app R).toFunctor.Full := hff.2
  have : (T.objects.prop R).IsClosedUnderIsomorphisms :=
    T.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms R
  exact (ClosedSubstack.mem_inverseImage_iff T _ R x).mpr
    ((T.objects.prop R).prop_of_iso ((w.left.app R).toFunctor.preimageIso (ez ≪≫ e.symm)) hz)

end HodgeAtoms.Stack
