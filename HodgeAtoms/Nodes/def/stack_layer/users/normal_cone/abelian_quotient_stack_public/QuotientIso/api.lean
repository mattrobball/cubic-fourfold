module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso

public section

open CategoryTheory

universe w v u

namespace HodgeAtoms.Stack

/-- The sheaf morphism underlying the torsor isomorphism of a composite quotient-object
morphism is the composite of the underlying sheaf morphisms. -/
@[blueprint "abelian_quotient_stack_quotient_isomorphism_comp_hom"]
theorem QuotientObject.quotientIso_comp_hom
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    {x y z : QuotientObject J A B d} (f : x ⟶ y) (g : y ⟶ z) :
    (QuotientIso.toIso (f ≫ g)).hom.hom =
      (QuotientIso.toIso f).hom.hom ≫ (QuotientIso.toIso g).hom.hom := by
  rfl

end HodgeAtoms.Stack
