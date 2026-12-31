module

public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical

public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe v' v u' u w w'

namespace HodgeAtoms.Stack

section Grothendieck

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete C ⥤ᵖ Cat.{v', u'}}

/-- The base of the vertical arrow is the identity. -/
theorem grothendieckVertical_base {U : C} {x y : F.obj ⟨U⟩} (θ : x ⟶ y) :
    (grothendieckVertical θ).base = 𝟙 U := by
  rfl

/-- The fibre part of the vertical arrow is the transport of the unit comparison followed by
the fibre arrow along the identification of the base with the identity. -/
theorem grothendieckVertical_fiber {U : C} {x y : F.obj ⟨U⟩} (θ : x ⟶ y) :
    (grothendieckVertical θ).fiber =
      eqToHom (congrArg (fun s => (F.map s.toLoc).toFunctor.obj x)
        (grothendieckVertical_base θ)) ≫
        ((F.mapId ⟨U⟩).hom.toNatTrans.app x ≫ θ) := by
  simp only [grothendieckVertical]
  exact (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
theorem grothendieckVertical_comp {U : C} {x y : F.obj ⟨U⟩} (θ : x ⟶ y)
    {p : F.Grothendieck} (b : U ⟶ p.base) (c : (F.map b.toLoc).toFunctor.obj y ⟶ p.fiber) :
    grothendieckVertical θ ≫ (⟨b, c⟩ : Pseudofunctor.Grothendieck.Hom ⟨U, y⟩ p) =
      (⟨b, (F.map b.toLoc).toFunctor.map θ ≫ c⟩ : Pseudofunctor.Grothendieck.Hom ⟨U, x⟩ p) := by
  obtain ⟨e, h⟩ := (Pseudofunctor.Grothendieck.Hom.ext_iff _ _).1
    (Category.id_comp (⟨b, 𝟙 _⟩ : (⟨U, x⟩ : F.Grothendieck) ⟶
      ⟨p.base, (F.map b.toLoc).toFunctor.obj x⟩))
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.id_comp b) ?_
  have h' := congrArg (· ≫ (F.map b.toLoc).toFunctor.map θ ≫ c) h
  simpa [grothendieckVertical] using h'

set_option backward.isDefEq.respectTransparency false in
theorem comp_grothendieckVertical {U : C} {x y : F.obj ⟨U⟩} (θ : x ⟶ y)
    {p : F.Grothendieck} (b : p.base ⟶ U) (c : (F.map b.toLoc).toFunctor.obj p.fiber ⟶ x) :
    (⟨b, c⟩ : Pseudofunctor.Grothendieck.Hom p ⟨U, x⟩) ≫ grothendieckVertical θ =
      (⟨b, c ≫ θ⟩ : Pseudofunctor.Grothendieck.Hom p ⟨U, y⟩) := by
  obtain ⟨e, h⟩ := (Pseudofunctor.Grothendieck.Hom.ext_iff _ _).1
    (Category.comp_id (⟨b, c⟩ : p ⟶ (⟨U, x⟩ : F.Grothendieck)))
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.comp_id b) ?_
  have h' := congrArg (· ≫ θ) h
  simpa [grothendieckVertical] using h'

end Grothendieck

end HodgeAtoms.Stack
