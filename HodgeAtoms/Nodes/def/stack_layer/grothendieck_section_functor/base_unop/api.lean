module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public section

open CategoryTheory Opposite
open scoped Bicategory

universe w z v u v' u'

namespace HodgeAtoms.Stack

variable {B : Type u} [Category.{v} B] (P : LocallyDiscrete B ⥤ᵖ Cat.{w, z})
  [∀ b, IsGroupoid (P.obj b)] {C : Type u'} [Category.{v'} C]

/-- The base of the image of an opposite arrow under the section functor along the double
opposite inclusion is the opposite of the base. -/
theorem grothSectionFunctor_map_base_unopUnop
    {z z' : ((unopUnop B).toPseudofunctor.comp P).CoGrothendieck} (φ : z ⟶ z') :
    HEq φ.base.unop ((grothSectionFunctor P (unopUnop B)).map φ.op).base := by
  with_unfolding_all exact HEq.rfl

end HodgeAtoms.Stack
