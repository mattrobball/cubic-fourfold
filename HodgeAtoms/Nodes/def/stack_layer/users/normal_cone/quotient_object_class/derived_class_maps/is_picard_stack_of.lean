module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_derived_complex
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_derived_complex.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.class_of_total

/-!
# Stacks equal to the Picard stack of an object of the derived category, and classes of their points
-/

public section

set_option autoImplicit false

universe u v w t

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The pseudofunctor `Pic` is the quotient stack of the good truncation, in degrees zero and one, of the chosen
complex representing the object `P` of the derived category. -/
def IsPicardStackOf (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    (Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) : Prop :=
  Pic = (PicardStackDiagram.ofArrow J
    ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
        (DerivedCategory.Q.objPreimage P))).diagram

/-- The condition that a pseudofunctor is the Picard stack of an object, written out. -/
theorem isPicardStackOf_iff (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    (Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) :
    IsPicardStackOf P Pic ↔ Pic = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram := by
  delta IsPicardStackOf
  with_reducible exact Iff.rfl

/-- The Picard stack of an object of the derived category is the quotient stack of the good truncation of the
chosen complex representing the object. -/
theorem isPicardStackOf_of_eq (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (h : Pic = picardStackOfDerivedComplex J P) :
    IsPicardStackOf P Pic := by
  subst h
  rw [isPicardStackOf_iff, picardStackOfDerivedComplex_eq_diagram]
  dsimp only [derivedPicardDiagram, Function.comp_apply]

/-- The class in the homology in degree one of `P` of a point of the Picard stack of `P`. -/
noncomputable def picardPointClass (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (h : IsPicardStackOf P Pic) (x : Pic.CoGrothendieck) :
    ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.obj (op x.base) := by
  with_reducible exact derivedPicardStackClass P ((isPicardStackOf_iff P Pic).1 h) x.base x.fiber

/-- The class of a point of the Picard stack is the class of the object over the base of the point. -/
theorem picardPointClass_eq (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (h : IsPicardStackOf P Pic) (x : Pic.CoGrothendieck) :
    picardPointClass P h x = derivedPicardStackClass P ((isPicardStackOf_iff P Pic).1 h) x.base x.fiber := by
  delta picardPointClass
  with_reducible rfl

/-- For a map from `x` to `y` in the total category of the Picard stack, the class of `x` is the restriction of the
class of `y`. -/
theorem picardPointClass_of_hom (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (h : IsPicardStackOf P Pic) {x y : Pic.CoGrothendieck} (m : x ⟶ y) :
    picardPointClass P h x =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map m.base.op (picardPointClass P h y) := by
  rw [picardPointClass_eq, picardPointClass_eq]
  with_reducible exact derivedPicardStackClass_of_hom P ((isPicardStackOf_iff P Pic).1 h) m

end HodgeAtoms.Stack
