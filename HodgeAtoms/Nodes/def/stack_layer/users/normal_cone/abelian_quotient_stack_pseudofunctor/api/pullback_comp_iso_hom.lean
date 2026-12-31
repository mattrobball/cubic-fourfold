module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullbackCompIso

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v u

/-- The underlying morphism of sheaves of sets of the component at `x` of the composition
restriction isomorphism `(a ≫ b)^* ≅ b^* ⋙ a^*` on `[B/A]` is the inverse of Mathlib's
`overMapPullbackComp` at `x.torsor.sheaf`. -/
@[blueprint "abelian_quotient_stack_pullback_comp_iso_hom"]
theorem QuotientObject.pullbackCompIso_hom_app_sheaf
    {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    {U W₀ V : C} (a : V ⟶ W₀) (b : W₀ ⟶ U) (x : sliceQuotientObjects J A B d U) :
    ((QuotientObject.pullbackCompIso J A B d a b).hom.app x).toIso.hom.hom =
      (J.overMapPullbackComp (Type w) a b).inv.app x.torsor.sheaf := by
  rfl

end HodgeAtoms.Stack
