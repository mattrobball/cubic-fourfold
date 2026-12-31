module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Isomorphic maps of stacks send an object to isomorphic objects. -/
theorem nonempty_obj_iso_of_stackHom_iso {X Y : StackInGroupoids.{0}}
    {f g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (h : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory f g))
    (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X.toSchPseudofunctor.obj T) :
    Nonempty ((f.app T).toFunctor.obj x ≅ (g.app T).toFunctor.obj x) := by
  obtain ⟨c⟩ := h
  exact ⟨⟨(c.hom.as.app T).toNatTrans.app x, (c.inv.as.app T).toNatTrans.app x,
    congrArg (fun m => (m.as.app T).toNatTrans.app x) c.hom_inv_id,
    congrArg (fun m => (m.as.app T).toNatTrans.app x) c.inv_hom_id⟩⟩

/-- Pulling a closed substack back in two steps is pulling it back along any map isomorphic to the
composite. -/
theorem ClosedSubstack.inverseImage_inverseImage_of_iso {X Y Z : StackInGroupoids.{0}}
    (C : ClosedSubstack Z) (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z)
    (h : StackInGroupoids.Hom X Z)
    (e : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.toSchPseudofunctor) (G := Z.toSchPseudofunctor)) (f.vcomp g) h)) :
    (C.inverseImage g).inverseImage f = C.inverseImage h := by
  have key : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X.toSchPseudofunctor.obj T),
      ((C.inverseImage g).inverseImage f).objects.prop T x ↔ (C.inverseImage h).objects.prop T x := by
    intro T x
    obtain ⟨i⟩ := nonempty_obj_iso_of_stackHom_iso e T x
    have := C.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    refine (ClosedSubstack.mem_inverseImage_iff _ f T x).trans
      ((ClosedSubstack.mem_inverseImage_iff C g T _).trans
        (Iff.trans ?_ (ClosedSubstack.mem_inverseImage_iff C h T x).symm))
    exact ⟨(C.objects.prop T).prop_of_iso i, (C.objects.prop T).prop_of_iso i.symm⟩
  exact le_antisymm (ClosedSubstack.le_iff.mpr fun T x => (key T x).mp)
    (ClosedSubstack.le_iff.mpr fun T x => (key T x).mpr)

end HodgeAtoms.Stack
