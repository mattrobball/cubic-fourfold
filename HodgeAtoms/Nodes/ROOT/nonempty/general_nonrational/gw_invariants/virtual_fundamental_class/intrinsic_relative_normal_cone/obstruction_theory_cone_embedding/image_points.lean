module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `ι : C ⟶ N` and `d : N ⟶ W` be morphisms of stacks and let `C` be equivalent to a closed
substack of `W` by an equivalence which followed by the inclusion is isomorphic to `ι` followed by
`d`. Then an object of `W` over a scheme `T` lies in the closed substack exactly when it is
isomorphic to the image under `d` of an object of `N` over `T` in the essential image of `ι`. -/
theorem ClosedSubstack.mem_iff_of_equivalence_image {S : Scheme.{u}} {C N : StackInGroupoids.{u}}
    (W : StackOver S) (V : ClosedSubstack W.X)
    (ι : StackInGroupoids.Hom C N) (d : StackInGroupoids.Hom N W.X)
    (e : Bicategory.Equivalence C.toSchPseudofunctor V.toStack.toSchPseudofunctor)
    (comm : Nonempty ((e.hom ≫ (V.inclusionOver W).left :
      C.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor) ≅ ι ≫ d))
    (T : Scheme.{u}) (z : W.X.toSchPseudofunctor.obj ⟨op T⟩) :
    V.objects.prop ⟨op T⟩ z ↔
      ∃ n : N.toSchPseudofunctor.obj ⟨op T⟩, (saturatedImage ι).prop ⟨op T⟩ n ∧
        Nonempty ((d.app ⟨op T⟩).toFunctor.obj n ≅ z) := by
  obtain ⟨c⟩ := comm
  have hiso : ∀ {x y : W.X.toSchPseudofunctor.obj ⟨op T⟩}, (x ≅ y) →
      V.objects.prop ⟨op T⟩ x → V.objects.prop ⟨op T⟩ y := fun i h =>
    (V.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩).of_iso i h
  -- the image in `W` of an object of `C`, computed in the two ways
  have hc : ∀ x : C.toSchPseudofunctor.obj ⟨op T⟩,
      Nonempty ((((e.hom.app ⟨op T⟩).toFunctor.obj x).obj : W.X.toSchPseudofunctor.obj ⟨op T⟩) ≅
        (d.app ⟨op T⟩).toFunctor.obj ((ι.app ⟨op T⟩).toFunctor.obj x)) := fun x =>
    have := W.X.isGroupoid T
    ⟨@asIso _ _ _ _ ((c.hom.as.app ⟨op T⟩).toNatTrans.app x) ((W.X.isGroupoid T).all_isIso _)⟩
  constructor
  · intro hz
    let x := (e.inv.app ⟨op T⟩).toFunctor.obj ⟨z, hz⟩
    let i : (e.hom.app ⟨op T⟩).toFunctor.obj x ≅ ⟨z, hz⟩ :=
      @asIso _ _ _ _ ((e.counit.hom.as.app ⟨op T⟩).toNatTrans.app ⟨z, hz⟩)
        ((V.toStack.isGroupoid T).all_isIso _)
    obtain ⟨j⟩ := hc x
    exact ⟨_, saturatedImage_obj_mem ι _ x, ⟨j.symm ≪≫ (V.objects.prop ⟨op T⟩).ι.mapIso i⟩⟩
  · rintro ⟨n, hn, ⟨i⟩⟩
    obtain ⟨x, ⟨k⟩⟩ := (saturatedImage_prop_iff ι _ n).mp hn
    obtain ⟨j⟩ := hc x
    exact hiso (j ≪≫ (d.app ⟨op T⟩).toFunctor.mapIso k ≪≫ i)
      ((e.hom.app ⟨op T⟩).toFunctor.obj x).property

end HodgeAtoms.Stack
