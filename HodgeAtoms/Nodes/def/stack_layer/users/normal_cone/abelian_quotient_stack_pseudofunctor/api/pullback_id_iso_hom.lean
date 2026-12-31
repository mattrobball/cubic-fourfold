module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackIdIso

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v u

/-- The underlying morphism of sheaves of sets of the component at `x` of the identity restriction
isomorphism `(𝟙 U)^* ≅ 𝟭` on `[B/A](U)` is Mathlib's `overMapPullbackId` at `x.torsor.sheaf`. -/
@[blueprint "abelian_quotient_stack_pullback_id_iso_hom"]
theorem QuotientObject.pullbackIdIso_hom_app_sheaf
    {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (U : C) (x : sliceQuotientObjects J A B d U) :
    ((QuotientObject.pullbackIdIso J A B d U).hom.app x).toIso.hom.hom =
      (J.overMapPullbackId (Type w) U).hom.app x.torsor.sheaf := by
  rfl

end HodgeAtoms.Stack
