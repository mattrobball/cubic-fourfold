module

public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import all HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w v v' u u'

/-- The saturated image in a fibre is the essential image of the component functor. -/
theorem saturatedImage_prop {B : Type u} [Bicategory.{w, v} B]
    {Y Z : Pseudofunctor B Cat.{v', u'}} (f : Y.StrongTrans Z) (T : B) :
    (saturatedImage f).prop T = (f.app T).toFunctor.essImage := by
  rfl

/-- An object lies in the saturated image of a strong transformation at a fibre
precisely when it lies in the essential image of the component functor. -/
theorem saturatedImage_prop_iff {B : Type u} [Bicategory.{w, v} B]
    {Y Z : Pseudofunctor B Cat.{v', u'}} (f : Y.StrongTrans Z)
    (T : B) (z : Z.obj T) :
    (saturatedImage f).prop T z ↔ (f.app T).toFunctor.essImage z :=
  Iff.rfl

/-- The image of an object under a component functor lies in the saturated image
of the strong transformation in that fibre. -/
theorem saturatedImage_obj_mem {B : Type u} [Bicategory.{w, v} B]
    {Y Z : Pseudofunctor B Cat.{v', u'}} (f : Y.StrongTrans Z)
    (T : B) (y : Y.obj T) :
    (saturatedImage f).prop T ((f.app T).toFunctor.obj y) :=
  Functor.obj_mem_essImage _ _

end HodgeAtoms.Stack
